import time,threading,pynvml as nv
class Sensor:
    def __init__(self):
        nv.nvmlInit();self.d=nv.nvmlDeviceGetHandleByIndex(0)
        self.run=True;self.rows=[]
        self.sample()
        self.t=threading.Thread(target=self.poll,daemon=True);self.t.start()
    def sample(self):
        p=nv.nvmlDeviceGetPowerUsage(self.d)
        try:e=nv.nvmlDeviceGetTotalEnergyConsumption(self.d)
        except nv.NVMLError:e=None
        self.rows.append([time.monotonic_ns(),p,e])
    def poll(self):
        while self.run:
            self.sample();time.sleep(.009)
    def stop(self):
        self.run=False;self.t.join();self.sample();return self.rows
